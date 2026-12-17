-- Prove2me | Theorems.hex_6b.hex_2d.Thm_GlobalTheory_TopVal_LevTw_chi_deep
-- name    : GlobalTheory.TopVal.LevTw.chi_deep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:01:16.897679+00:00
-- url     : https://prove2.me/theorems/6b2d1cf3-c8d2-50c6-86b0-426a10edc25c
-- title:
--   Lev Tw: chi deep
-- statement:
--   The Lev Tw construction uses the chi deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean#L27-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean#L27-L94

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_1f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevIsReadsTw
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterEqOneOfDeepAtSplitBadPlace
import Definitions.hex_e9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTrivialNearOneOfLocalBadPlaces
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyNhdsOneAdelicMatrixCongruentOneAtPrime
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_0a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBadPrimeOverBadPlaceOfChain
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_87.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClass
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopVal GlobalTheory.TopVal.LevTw
open NumberField IsDedekindDomain Formalism.BasicNotions _root_.Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
set_option maxHeartbeats 1000000

theorem GlobalTheory.TopVal.LevTw.chi_deep (hc : CMData F E) {n T f : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : J = 1) {bad : Set (HeightOneSpectrum (𝓞 F))}
    (S : StepLevel F E hc.sig J T f bad) (m : ℕ) (hm : 0 < m) (hchi : ∀ κ : S.U, S.chi κ ^ m = 1) (P : HeightOneSpectrum (𝓞 E))
    (hne : conjPrime₂ P ≠ P) (hcj : (conjPrime₂ P).under (𝓞 F) = P.under (𝓞 F))
    (hq : Valued.v ((qOf P : ℕ) : P.adicCompletion E) = WithZero.exp (-1 : ℤ)) (v : HeightOneSpectrum (𝓞 F))
    (hv : IsOver v P) :
    ∃ N : ℕ, ∀ x : S.U, (∀ v', v' ≠ v → bc (prV (E := E) v') x.1 = 1) → ∀ w : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F),
      GlobalTheory.TwU.CongAt P N w → bc (prV (E := E) v) x.1 = bc (prV (E := E) v) w → S.chi x = 1 := by sorry
