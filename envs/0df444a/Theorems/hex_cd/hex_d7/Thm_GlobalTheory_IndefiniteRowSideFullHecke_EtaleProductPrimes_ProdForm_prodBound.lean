-- Prove2me | Theorems.hex_cd.hex_d7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EtaleProductPrimes_ProdForm_prodBound
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes.ProdForm.prodBound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:13:54.406286+00:00
-- url     : https://prove2.me/theorems/cdd79ee8-6305-538b-95e4-cf3641f4e0d9
-- title:
--   Prod Form: prod Bound
-- statement:
--   The Prod Form construction uses the prod Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/EtaleProductPrimes.lean#L56-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/EtaleProductPrimes.lean#L56-L65

import Mathlib
import Definitions.hex_56.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_Adm3OfExtension
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_69.hex_ab.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAt
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_7b.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_EtaleProductPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes
open NumberField ReciprocityTheory.ChartRestriction.G.I2
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EtaleProductPrimes.ProdForm.prodBound {X : PT E} {s : (Fin 1 → Vsp X.dim) → ℂ} {r1 : ℕ} {Nc : ℝ} {i : ℕ} {y : ℝ}
    (h : ProdForm X s r1 Nc i y) : ProdBound X s r1 Nc i y := by sorry
