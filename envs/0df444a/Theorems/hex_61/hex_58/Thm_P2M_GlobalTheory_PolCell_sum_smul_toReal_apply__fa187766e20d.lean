-- Prove2me | Theorems.hex_61.hex_58.Thm_P2M_GlobalTheory_PolCell_sum_smul_toReal_apply__fa187766e20d
-- name    : P2M_GlobalTheory_PolCell_sum_smul_toReal_apply__fa187766e20d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:11:26.87041+00:00
-- url     : https://prove2.me/theorems/615819c2-d24a-5030-9c60-fc430e09cd5e
-- title:
--   P2 M Global Theory Pol Cell sum smul to Real apply  fa187766e20d: P2 M Global Theory Pol Cell sum smul to Real apply  fa187766e20d
-- statement:
--   The P2 M Global Theory Pol Cell sum smul to Real apply  fa187766e20d construction uses the P2 M Global Theory Pol Cell sum smul to Real apply  fa187766e20d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCellOfContactSetIntInequalities.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCellOfContactSetIntInequalities.lean#L17-L19

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_e1.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinkowskiWeylOrthantConeIntegralConstraintsStatement
import Definitions.hex_9b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCellOfContactSetIntInequalities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolCell
variable {X : Type} [AddCommGroup X] {m : ℕ}

theorem P2M_GlobalTheory_PolCell_sum_smul_toReal_apply__fa187766e20d (t : Fin m → ℝ) (u : Fin m → LinearMap.BilinForm ℤ X) (y z : X) :
    (∑ i, t i • toReal (u i)) y z = ∑ i, t i * (u i y z : ℝ) := by sorry

alias «GlobalTheory».«PolCell».«sum_smul_toReal_apply'» := P2M_GlobalTheory_PolCell_sum_smul_toReal_apply__fa187766e20d
