-- Prove2me | Theorems.hex_90.hex_43.Thm_GlobalTheory_Mem_LiftProjOnto_lPrj_surjective
-- name    : GlobalTheory.Mem.LiftProjOnto.lPrj_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:09:39.551171+00:00
-- url     : https://prove2.me/theorems/9043c811-b741-5d34-be2a-dabace818bdc
-- title:
--   Lift Proj Onto: l Prj surjective
-- statement:
--   The Lift Proj Onto construction uses the l Prj surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LPrjSurjective.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LPrjSurjective.lean#L9-L12

import Mathlib
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LPrjSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain Formalism.L2.DIV Formalism.L2.Indef
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftProjOnto

theorem GlobalTheory.Mem.LiftProjOnto.lPrj_surjective : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (Zs : DefSub A.fam.amb) (k : Fin D.R.m) (t : T) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (j : (Fin (lDim D A P ψ k t) → D.what₂.LL) →ₛₗ[D.what₂.embLL] W) (op : W →ₗ[ℂ] W), A.fam.Ok 1 → FormsTie D.what₂.embLL j (lH D A P ψ k t) (lE D A P ψ k t) op → Function.Surjective (lPrj D A P ψ Zs k t).mulVec := by sorry
