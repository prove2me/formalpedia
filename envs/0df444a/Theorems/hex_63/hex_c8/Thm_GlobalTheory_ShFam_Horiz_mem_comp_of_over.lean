-- Prove2me | Theorems.hex_63.hex_c8.Thm_GlobalTheory_ShFam_Horiz_mem_comp_of_over
-- name    : GlobalTheory.ShFam.Horiz.mem_comp_of_over
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:01:52.816645+00:00
-- url     : https://prove2.me/theorems/63c899ce-1c91-57bf-9f5e-1fecbf331bb4
-- title:
--   Horiz: mem comp of over
-- statement:
--   The Horiz construction uses the mem comp of over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagTorusAlgebraicallyClosed.lean#L39-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlagTorusAlgebraicallyClosed.lean#L39-L51

import Mathlib
import Definitions.hex_3f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtFJQOver
import Definitions.hex_f8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivComp
import Definitions.hex_42.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompSplitPfD
import Definitions.hex_18.hex_1b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NoBase
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagTorusAlgebraicallyClosed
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
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Horiz
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : Model Xo c β} {F : Type} [Field F] {e : F ≃+* c.F}

theorem GlobalTheory.ShFam.Horiz.mem_comp_of_over (C : FlagCpt Z e) {w w' : C.Y.X} {ξ ξ' : Xo.XF c} (h : C.π w = Z.jQ ξ) (h' : C.π w' = Z.jQ ξ')
    (W : Comp Xo c) (hξ : ξ ∈ W.1) : ξ' ∈ W.1 := by sorry
