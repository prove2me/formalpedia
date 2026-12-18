-- Prove2me | Theorems.hex_6c.hex_6b.Thm_P2M_UpperTheory_TNZ_Isotypic__mem_eig_iff_38ad43a38685
-- name    : P2M_UpperTheory_TNZ_Isotypic__mem_eig_iff_38ad43a38685
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:22:02.291701+00:00
-- url     : https://prove2.me/theorems/6c6bdd84-3bec-5af0-9184-bc0d89932f0f
-- title:
--   P2 M Upper Theory TNZ Isotypic  mem eig iff 38ad43a38685: P2 M Upper Theory TNZ Isotypic  mem eig iff 38ad43a38685
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  mem eig iff 38ad43a38685 construction uses the P2 M Upper Theory TNZ Isotypic  mem eig iff 38ad43a38685 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L234-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L234-L243

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_9e.hex_5a.Thm_GlobalTheory_TraceLattice_mem_eig_iff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem P2M_UpperTheory_TNZ_Isotypic__mem_eig_iff_38ad43a38685 (a : WDRep h V) {m : ℕ} (ψ : Fin m → Weil h →* ℂˣ) (b : Fin m) {v : V} :
    v ∈ eigSub (Rg a ψ) (chig a ψ b) ↔ ∀ t : Ine (F := E) A, a.ρ (ineIncl h t) v = (ψ b (ineIncl h t) : ℂ) • v := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«mem_eig_iff» := P2M_UpperTheory_TNZ_Isotypic__mem_eig_iff_38ad43a38685
