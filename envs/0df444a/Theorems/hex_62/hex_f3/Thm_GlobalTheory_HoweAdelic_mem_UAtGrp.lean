-- Prove2me | Theorems.hex_62.hex_f3.Thm_GlobalTheory_HoweAdelic_mem_UAtGrp
-- name    : GlobalTheory.HoweAdelic.mem_UAtGrp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:54:01.293989+00:00
-- url     : https://prove2.me/theorems/62f30672-960d-58ef-8b7a-78d9a3efd51a
-- title:
--   Howe Adelic: mem UAt Grp
-- statement:
--   The Howe Adelic construction uses the mem UAt Grp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocSubSB.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsLocSubSB.lean#L36-L36

import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.HoweAdelic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E) {n : ℕ} (X : Spc F E n)

theorem GlobalTheory.HoweAdelic.mem_UAtGrp {R : Type} [Zero R] (ev : AF F → R) (g : UA σ X.J) : g ∈ UAtGrp σ X ev ↔ g ∈ UAt σ X ev := by sorry
