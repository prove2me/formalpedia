-- Prove2me | Theorems.hex_74.hex_a7.Thm_GlobalTheory_StdPar_UnipCrit_colPerp_anti
-- name    : GlobalTheory.StdPar.UnipCrit.colPerp_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:47:03.190979+00:00
-- url     : https://prove2.me/theorems/74a70ea0-3381-5d7f-9b48-c496c70734c2
-- title:
--   Unip Crit: col Perp anti
-- statement:
--   The Unip Crit construction uses the col Perp anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicColumnStable.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StandardParabolicColumnStable.lean#L23-L26

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicColumnStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
open Matrix
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.UnipCrit
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} {r : ℕ}
omit [NumberField E]

theorem GlobalTheory.StdPar.UnipCrit.colPerp_anti (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (X : Matrix (Fin n) (Fin r) E)
    {I I' : Set (Fin r)} (h : I ⊆ I') :
    GlobalTheory.StdPar.colPerp σ J X I' ≤ GlobalTheory.StdPar.colPerp σ J X I := by sorry
