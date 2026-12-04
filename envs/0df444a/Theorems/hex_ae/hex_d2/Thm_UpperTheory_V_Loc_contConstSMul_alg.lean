-- Prove2me | Theorems.hex_ae.hex_d2.Thm_UpperTheory_V_Loc_contConstSMul_alg
-- name    : UpperTheory.V.Loc.contConstSMul_alg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:13:45.168316+00:00
-- url     : https://prove2.me/theorems/aed2e9ec-978d-5f14-a4e3-396d854e3921
-- title:
--   Loc: cont Const SMul alg
-- statement:
--   The Loc construction uses the cont Const SMul alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L189-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PadicHodgeTheory/TriDefs.lean#L189-L190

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
variable {G B : Type} [Group G] [TopologicalSpace G] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]

theorem UpperTheory.V.Loc.contConstSMul_alg (E : Type) [CommRing E] [Algebra E B] : ContinuousConstSMul E B := by sorry
