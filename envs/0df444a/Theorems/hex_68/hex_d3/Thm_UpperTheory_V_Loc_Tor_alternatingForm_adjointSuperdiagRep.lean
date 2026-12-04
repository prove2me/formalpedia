-- Prove2me | Theorems.hex_68.hex_d3.Thm_UpperTheory_V_Loc_Tor_alternatingForm_adjointSuperdiagRep
-- name    : UpperTheory.V.Loc.Tor.alternatingForm_adjointSuperdiagRep
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:42:13.884022+00:00
-- url     : https://prove2.me/theorems/68d34b0d-24ce-5614-bb0c-e3ab2248b156
-- title:
--   Tor: alternating Form adjoint Superdiag Rep
-- statement:
--   The Tor construction uses the alternating Form adjoint Superdiag Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L97-L103

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
open UpperTheory.V.Loc.Tor
variable {η : G →* ℤˣ} (T : Tor η B)

theorem UpperTheory.V.Loc.Tor.alternatingForm_adjointSuperdiagRep (g : G) (v w : B × B) : omg (T.M1 g v) (T.M1 g w) = T.χ2 g * omg v w := by sorry
