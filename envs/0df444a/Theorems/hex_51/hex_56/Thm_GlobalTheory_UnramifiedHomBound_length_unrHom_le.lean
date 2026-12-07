-- Prove2me | Theorems.hex_51.hex_56.Thm_GlobalTheory_UnramifiedHomBound_length_unrHom_le
-- name    : GlobalTheory.UnramifiedHomBound.length_unrHom_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:13.47787+00:00
-- url     : https://prove2.me/theorems/5156b47b-d69d-5d02-b4fc-19929e6bc9fd
-- title:
--   Unramified Hom Bound: length unr Hom le
-- statement:
--   The Unramified Hom Bound construction uses the length unr Hom le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedHomsBoundedByClassNumberOfArtin.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedHomsBoundedByClassNumberOfArtin.lean#L48-L61

import Mathlib
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedGaloisHomsBoundedClassNumberOfArtinRecStatement
import Definitions.hex_a5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedHomsBoundedByClassNumberOfArtin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.UnramifiedHomBound

theorem GlobalTheory.UnramifiedHomBound.length_unrHom_le (h : ReciprocityTheory.ChartRestriction.T2.VhE) (D : D7) (i : D.nd.Loc) :
    Module.length (D.nd.O i) ↥(TruncatedSeriesCountingIdentities.unrHom i) ≤
      Module.length (D.nd.O i) (D.nd.O i ⧸ Ideal.span {((D.nd.l i : ℕ) : D.nd.O i)}) *
        (padicValNat (D.nd.l i) (classNumber D.host.E) : ℕ∞) := by sorry
