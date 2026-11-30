-- Prove2me | Theorems.hex_d5.hex_f8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugateFieldNorm_CorePar_norm_embedding_hostFormConstant_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.norm_embedding_hostFormConstant_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:50:21.460593+00:00
-- url     : https://prove2.me/theorems/d5f8c399-5cd1-5d47-af19-c6d3918f3c9b
-- title:
--   Core Par: norm embedding host Form Constant eq
-- statement:
--   The Core Par construction uses the norm embedding host Form Constant eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/ConjugateFieldNorm.lean#L195-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/ConjugateFieldNorm.lean#L195-L201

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.norm_embedding_hostFormConstant_eq (τ : E →+* ℂ) : ‖τ Q.xi0‖ = Q.xiAbs := by sorry
