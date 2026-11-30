-- Prove2me | Theorems.hex_61.hex_07.Thm_UpperTheory_Gal_TypesAndIwahori_mem_typeSp
-- name    : UpperTheory.Gal.TypesAndIwahori.mem_typeSp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:22:35.919358+00:00
-- url     : https://prove2.me/theorems/610710c0-008c-5e9d-97eb-e94ded79b313
-- title:
--   Types And Iwahori: mem type Sp
-- statement:
--   The Types And Iwahori construction uses the mem type Sp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/HasTypeVecIff.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/HasTypeVecIff.lean#L39-L40

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_08.hex_da.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_GIface
import Definitions.hex_84.hex_d6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_HasTypeVecIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.Gal UpperTheory.Gal.TypesAndIwahori
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem UpperTheory.Gal.TypesAndIwahori.mem_typeSp {π : Representation ℂ (GL n k) V} {e : (Σ a, m a) ≃ n} {θ : α → 𝓀[k]ˣ →* ℂˣ} {v : V} :
    v ∈ typeSp π e θ ↔ ∀ g : parahoric k e, π g v = (typeChar e θ g : ℂ) • v := by sorry
