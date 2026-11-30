-- Prove2me | Theorems.hex_c7.hex_7f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugateFieldNorm_CorePar_xiAbsModels_of_pins
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.xiAbsModels_of_pins
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:02:13.024793+00:00
-- url     : https://prove2.me/theorems/c77f6bbe-6e41-4f27-9a88-bd93f6cb0ef9
-- title:
--   Core Par: xi Abs Models of pins
-- statement:
--   The Core Par construction uses the xi Abs Models of pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/ConjugateFieldNorm.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/ConjugateFieldNorm.lean#L278-L281

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_19.hex_8a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntegrableOnIntegrand
import Definitions.hex_12.hex_6c.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ConjugateFieldNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open scoped TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Algebra F E]
open GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar
variable {F} {R : Nums E} (Q : CorePar F R)

theorem GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.xiAbsModels_of_pins (h : Q.Pins) : Q.XiAbsModels := by sorry
