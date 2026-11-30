-- Prove2me | Theorems.hex_d6.hex_27.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ConjugateFieldNorm_CorePar_nrm_le_one_iff
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.nrm_le_one_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:12:12.23467+00:00
-- url     : https://prove2.me/theorems/d627f7de-092d-4327-817d-f3d4faec109f
-- title:
--   Core Par: nrm le one iff
-- statement:
--   The Core Par construction uses the nrm le one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/ConjugateFieldNorm.lean#L266-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/ConjugateFieldNorm.lean#L266-L267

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.ConjugateFieldNorm.CorePar.nrm_le_one_iff {j : R.J} {la : HeightOneSpectrum (𝓞 Q.c.F)} (y : Q.Pt j la) (f : Q.Rules j) :
    Q.nrm y f ≤ 1 ↔ 0 ≤ Q.vAt_vw y f := by sorry
