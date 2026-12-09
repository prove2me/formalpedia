-- Prove2me | Theorems.hex_b9.hex_95.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_mem_Pol_rename
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.mem_Pol_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T18:02:58.778018+00:00
-- url     : https://prove2.me/theorems/b995027a-2447-500c-9122-de032b931a87
-- title:
--   Genus Gluing: mem Pol rename
-- statement:
--   The Genus Gluing construction uses the mem Pol rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L114-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXRen.lean#L114-L142

import Definitions.hex_b8.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsDef
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_00.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXRen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt
variable {p f : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p f) O]
open Classical

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.mem_Pol_rename {R : Type} [CommRing R] {ι ι' : Type} [Fintype ι] {k k' : ℕ} (e : ι → ι')
    (he : Function.Injective e) (hk : k = k') (d : ι → ℕ) (F : MvPolynomial (ι × Fin k) R) (hF : F ∈ Pol R k d) :
    rename (renV e hk) F ∈ Pol R k' (fun l => ∑ i : ι, if e i = l then d i else 0) := by sorry
