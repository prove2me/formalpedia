-- Prove2me | Theorems.hex_84.hex_6b.Thm_GlobalTheory_DblWeilCoord_exists_isSkew_dbl
-- name    : GlobalTheory.DblWeilCoord.exists_isSkew_dbl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:27:13.6855+00:00
-- url     : https://prove2.me/theorems/846be18c-8694-5fd3-b321-2bb067d0f647
-- title:
--   Dbl Weil Coord: exists is Skew dbl
-- statement:
--   The Dbl Weil Coord construction uses the exists is Skew dbl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingDarbouxPairSetting.lean#L57-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingDarbouxPairSetting.lean#L57-L107

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharactersRestrictionEta
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinatesStatement
import Definitions.hex_0f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabSkew
import Definitions.hex_5e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingDarbouxPairSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
noncomputable section
open GlobalTheory GlobalTheory.DblWeilCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.DblWeilCoord.exists_isSkew_dbl (B : Base F E) (hcm : IsCMExt F E σ) {n r s : ℕ} (W : Spc F E n) (hW : W.IsSkew σ B r s)
    (J₂ : Matrix (Fin (n + n)) (Fin (n + n)) E) (hJ : J₂ = dblGram finSumFinEquiv W.J) :
    ∃ (L : Submodule (𝓞 E) (Fin (n + n) → E)) (θ : InfinitePlace F → Matrix (Fin (n + n)) (Fin (n + n)) ℂ)
      (bas : ∀ v : Pl F, GL (Fin (n + n)) (Fv F v)), (Spc.mk J₂ L θ bas).IsSkew σ B (r + s) (s + r) := by sorry
