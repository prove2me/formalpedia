-- Prove2me | Theorems.hex_90.hex_71.Thm_GlobalTheory_OneMapAllCompare_prime_to_bad
-- name    : GlobalTheory.OneMapAllCompare.prime_to_bad
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:46:56.712998+00:00
-- url     : https://prove2.me/theorems/9071f20d-5a05-502b-96c7-4cd15cd5e3f8
-- title:
--   One Map All Compare: prime to bad
-- statement:
--   The One Map All Compare construction uses the prime to bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapAllComparison.lean#L185-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMapAllComparison.lean#L185-L215

import Mathlib
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_be.hex_e9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IotaEmbeddingColumns
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMapAllComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.OneMapAllCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.FWT Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)

theorem GlobalTheory.OneMapAllCompare.prime_to_bad {E : Type} [Field E] [NumberField E] {n bad : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} {cc cb : Ideal (𝓞 E)}
    (hT : (⟨L⟩ : GenLat E n).TrivAt bad) (hc : cc ⊔ cb = ⊤)
    (hd : Submodule.span (𝓞 E) (detSet L) * idlE cb = idlE cc) : cc ⊔ Ideal.span {((bad : ℕ) : 𝓞 E)} = ⊤ := by sorry
