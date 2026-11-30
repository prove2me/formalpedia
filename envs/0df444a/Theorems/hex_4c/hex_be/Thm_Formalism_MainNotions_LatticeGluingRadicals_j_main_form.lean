-- Prove2me | Theorems.hex_4c.hex_be.Thm_Formalism_MainNotions_LatticeGluingRadicals_j_main_form
-- name    : Formalism.MainNotions.LatticeGluingRadicals.j_main_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:15:36.081434+00:00
-- url     : https://prove2.me/theorems/4cbeccc4-dc91-5500-b456-e42b52783708
-- title:
--   Lattice Gluing Radicals: j main form
-- statement:
--   The Lattice Gluing Radicals construction uses the j main form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7699-L7754
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LatticeGluingRadicals.lean#L7699-L7754

import Mathlib
import Definitions.hex_42.hex_45.Def_Formalism_GelfandTransference_HadamardGelfand_Hadamard
import Definitions.hex_82.hex_fc.Def_Formalism_FlagUnipotentLattices_SignaturePreservingEntryNorms
import Definitions.hex_4e.hex_c6.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_e3.hex_58.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualOrthSum
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_d7.hex_ae.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobalAssemblyOfStatements
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
import Definitions.hex_6e.hex_dc.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SignatureConjugationInvariant
import Definitions.hex_95.hex_82.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JExistsNatSmulMemL
import Definitions.hex_09.hex_db.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MExistsNatSmulMem
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LatticeGluingRadicals
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {e : ℕ}

theorem Formalism.MainNotions.LatticeGluingRadicals.j_main_form (hS : StarConj E) {Q₁ Q₂ : Submodule E S.V} (e1 : finrank E Q₁ = e) (e2 : finrank E Q₂ = e)
    (p1 : ∀ τ : E →+* ℂ, ∀ x ∈ Q₁, x ≠ 0 → 0 < nrm S τ x)
    (p2 : ∀ τ : E →+* ℂ, ∀ x ∈ Q₂, x ≠ 0 → 0 < nrm S τ x)
    {L₁ L₂ : Submodule (𝓞 E) S.V} (f1 : L₁.FG) (f2 : L₂.FG) (sp1 : spanE S L₁ = Q₁) (sp2 : spanE S L₂ = Q₂)
    (bb : S.V →ₗ⋆[E] S.V →ₗ[E] E) (hnd : ∀ y ∈ Q₂, (∀ x ∈ Q₁, bb x y = 0) → y = 0) (g : ℕ) (hg : 0 < g)
    (hint : ∀ x ∈ L₁, ∀ y ∈ L₂, ∃ o : 𝓞 E, bb x y = (g : E) * (o : E))
    (hbd : ∀ τ : E →+* ℂ, ∀ x ∈ Q₁, ∀ y ∈ Q₂,
      ‖τ (bb x y)‖ ≤ 2 * Real.sqrt (nrm S τ x) * Real.sqrt (nrm S τ y)) :
    (g : ℝ) ^ (e * finrank ℚ E) ≤ 2 ^ (e * finrank ℚ E) * latDet S L₁ * latDet S L₂ := by sorry
