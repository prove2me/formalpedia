-- Prove2me | Theorems.hex_b7.hex_46.Thm_P2M_GlobalTheory_Published_LanglandsSumMultiplicityOne_isL_prod__5fd735207dea
-- name    : P2M_GlobalTheory_Published_LanglandsSumMultiplicityOne_isL_prod__5fd735207dea
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:20:03.293584+00:00
-- url     : https://prove2.me/theorems/b7465cf2-b01b-55fd-a316-74e120393b44
-- title:
--   P2 M Global Theory Published Langlands Sum Multiplicity One is L prod  5fd735207dea: P2 M Global Theory Published Langlands Sum Multiplicity One is L prod  5fd735207dea
-- statement:
--   The P2 M Global Theory Published Langlands Sum Multiplicity One is L prod  5fd735207dea construction uses the P2 M Global Theory Published Langlands Sum Multiplicity One is L prod  5fd735207dea property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/LanglandsSumMultiplicityOne.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/LanglandsSumMultiplicityOne.lean#L28-L32

import Mathlib
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_db.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsSumMultiplicityOne_ba179bc8104ed7c4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Published
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
  {𝔪 𝔫 : Multiset (Segment k)} {r t : ℕ} {π₁ : IrrRep (GL (Fin r) k)} {π₂ : IrrRep (GL (Fin t) k)}

theorem P2M_GlobalTheory_Published_LanglandsSumMultiplicityOne_isL_prod__5fd735207dea (H : LanglandsSumMultiplicityOne) (h₁ : IsL 𝔪 π₁.ρ) (h₂ : IsL 𝔫 π₂.ρ)
    (hi : (prod₂ π₁.ρ π₂.ρ).IsIrreducible) : IsL (𝔪 + 𝔫) (prod₂ π₁.ρ π₂.ρ) := by sorry

alias «GlobalTheory».«Published».«LanglandsSumMultiplicityOne».«isL_prod₂» := P2M_GlobalTheory_Published_LanglandsSumMultiplicityOne_isL_prod__5fd735207dea
