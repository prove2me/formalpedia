-- Prove2me | Theorems.hex_bb.hex_fa.Thm_GlobalTheory_Cusp_mem_extSub_of_adelic
-- name    : GlobalTheory.Cusp.mem_extSub_of_adelic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:14:55.136612+00:00
-- url     : https://prove2.me/theorems/bbfa6c89-a497-5e41-8237-12298df1ce8c
-- title:
--   Cusp: mem ext Sub of adelic
-- statement:
--   The Cusp construction uses the mem ext Sub of adelic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L331-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/WittIndexEqZeroIff.lean#L331-L343

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.AdelicU
variable {hc : CMData F E} {V : HSpace E} {A B W : Submodule E V.V} {g : GAd hc.sig V.gram}

theorem GlobalTheory.Cusp.mem_extSub_of_adelic {y : Fin V.rank → AF F ⊗[F] E}
    (h : ∀ w, mapVec V (evInf F w) y ∈ extSub (F := F) V w.Completion W)
    (h' : ∀ v, mapVec V (evFin F v) y ∈ extSub (F := F) V (Fv F v) W) : y ∈ extSub (F := F) V (AF F) W := by sorry
