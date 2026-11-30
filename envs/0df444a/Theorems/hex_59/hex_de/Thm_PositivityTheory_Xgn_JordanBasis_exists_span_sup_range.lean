-- Prove2me | Theorems.hex_59.hex_de.Thm_PositivityTheory_Xgn_JordanBasis_exists_span_sup_range
-- name    : PositivityTheory.Xgn.JordanBasis.exists_span_sup_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:28:15.495599+00:00
-- url     : https://prove2.me/theorems/59de7682-bb48-455c-b995-5f3184773c23
-- title:
--   Jordan Basis: exists span sup range
-- statement:
--   The Jordan Basis construction uses the exists span sup range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/JordanBasisNilpotent.lean#L5-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/JordanBasisNilpotent.lean#L5-L34

import Mathlib
import Definitions.hex_2b.hex_27.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_JordanBasisNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JordanBasis

theorem PositivityTheory.Xgn.JordanBasis.exists_span_sup_range {k W : Type} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] (π : Module.End k W) (r : ℕ)
    (h : Module.finrank k (LinearMap.ker π) ≤ r) :
    ∃ x : Fin r → W, ∀ v : W, ∃ a ∈ Submodule.span k (Set.range x), ∃ u : W, v = a + π u := by sorry
