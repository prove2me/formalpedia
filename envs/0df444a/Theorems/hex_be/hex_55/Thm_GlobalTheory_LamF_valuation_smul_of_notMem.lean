-- Prove2me | Theorems.hex_be.hex_55.Thm_GlobalTheory_LamF_valuation_smul_of_notMem
-- name    : GlobalTheory.LamF.valuation_smul_of_notMem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:22:42.133631+00:00
-- url     : https://prove2.me/theorems/be55f17e-b881-597a-a784-7b2cd7a91cb0
-- title:
--   Lam F: valuation smul of not Mem
-- statement:
--   The Lam F construction uses the valuation smul of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDetIdealLocalGenFullLattice.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsDetIdealLocalGenFullLattice.lean#L32-L37

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ValuationLeIffExistsSmulMem
import Definitions.hex_d2.hex_3d.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_CMIdealValuations_ProdMulLeDetIdeal
import Definitions.hex_46.hex_df.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDetIdealLocalGenFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.LamCM WithZero
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LamF
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LamF.valuation_smul_of_notMem (p : HeightOneSpectrum (𝓞 K)) {s : 𝓞 K} (hs : s ∉ p.asIdeal) (c : K) :
    p.valuation K (s • c) = p.valuation K c := by sorry
