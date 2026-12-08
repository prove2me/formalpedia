-- Prove2me | Theorems.hex_ab.hex_99.Thm_GlobalTheory_EisMaxCompare_iwasawa_fin
-- name    : GlobalTheory.EisMaxCompare.iwasawa_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:23:24.069477+00:00
-- url     : https://prove2.me/theorems/ab994c66-900f-5a3e-b4b8-3c2905133ff7
-- title:
--   Eis Max Compare: iwasawa fin
-- statement:
--   The Eis Max Compare construction uses the iwasawa fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EisensteinMaximalParabolicIff.lean#L130-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EisensteinMaximalParabolicIff.lean#L130-L155

import Mathlib
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelEisenstein_DeterminantHeightFlags
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionIsotropicStabilizerArchimedean
import Definitions.hex_2d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwasawaDecompositionAdelic
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionNonsplitPlace
import Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalDecompositionSplitPlace
import Definitions.hex_e3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsConjStabilizersSelfDualLatticesUnramified
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_d6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVector
import Definitions.hex_1f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EisensteinMaximalParabolicIff
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Doubling Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField GlobalTheory.EisLine GlobalTheory.Eis
  IsDedekindDomain TensorProduct
open Formalism.UG (cT UJ bc IsInertAt)
open GlobalTheory GlobalTheory.EisMaxCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.EisMaxCompare.iwasawa_fin {σ : E →ₐ[F] E} (hc : IsCMExt F E σ) (hu : Algebra.Unramified (𝓞 F) (𝓞 E)) {n j : ℕ}
    {J : Matrix (Fin n) (Fin n) E} (hJ : IsHermND σ J) {C C' : Matrix (Fin n) (Fin j) E}
    (hCC : cT (σ : E →+* E) C * J * C = 0) (hCC' : cT (σ : E →+* E) C * J * C' = 1)
    (hC'C : cT (σ : E →+* E) C' * J * C = 1) (hC'C' : cT (σ : E →+* E) C' * J * C' = 0)
    {L : Submodule (𝓞 E) (Fin n → E)} [Submodule.IsLattice E L] (v : HeightOneSpectrum (𝓞 F))
    (hL : IsSelfDualAt σ J L v) (y : GLoc σ J v) :
    ∃ q : GLoc σ J v, ∃ k ∈ stabLoc σ J L v, Keeps (Fv F v) C q ∧ y = q * k := by sorry
