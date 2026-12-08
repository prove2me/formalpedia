-- Prove2me | Theorems.hex_b4.hex_f2.Thm_GlobalTheory_EisMaxCompare_mem_parFlag_of_local
-- name    : GlobalTheory.EisMaxCompare.mem_parFlag_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T04:05:14.85206+00:00
-- url     : https://prove2.me/theorems/b4f2eca5-cb56-59c3-bf09-bddac4526e2c
-- title:
--   Eis Max Compare: mem par Flag of local
-- statement:
--   The Eis Max Compare construction uses the mem par Flag of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EisensteinMaximalParabolicIff.lean#L101-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/EisensteinMaximalParabolicIff.lean#L101-L128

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
omit [NumberField E]

theorem GlobalTheory.EisMaxCompare.mem_parFlag_of_local {σ : E →ₐ[F] E} {n j : ℕ} {J : Matrix (Fin n) (Fin n) E} {C : Matrix (Fin n) (Fin j) E}
    {D : Matrix (Fin j) (Fin n) E} (h : D * C = 1) (p : GAd σ J)
    (hw : ∀ w : InfinitePlace F, Keeps w.Completion C (projArch σ J w p))
    (hv : ∀ v, Keeps (Fv F v) C (proj σ J v p)) : p ∈ parFlag σ J C fun _ => 0 := by sorry
