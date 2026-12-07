-- Prove2me | Theorems.hex_bf.hex_65.Thm_GlobalTheory_VarPts_isClosed_fromSpec_of_isMaximal
-- name    : GlobalTheory.VarPts.isClosed_fromSpec_of_isMaximal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:39:25.458871+00:00
-- url     : https://prove2.me/theorems/bf6530d6-97fc-5d84-afcd-8408e887eafd
-- title:
--   Var Pts: is Closed from Spec of is Maximal
-- statement:
--   The Var Pts construction uses the is Closed from Spec of is Maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedFromSpecOfIsMaximal.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClosedFromSpecOfIsMaximal.lean#L9-L18

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_76.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedFromSpecOfIsMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.VarPts

theorem GlobalTheory.VarPts.isClosed_fromSpec_of_isMaximal : ∀ (F : Type) [Field F] (Y : Var F) (V : Y.X.Opens) (hV : IsAffineOpen V) (p : PrimeSpectrum Γ(Y.X, V)),
    p.asIdeal.IsMaximal → IsClosed ({hV.fromSpec p} : Set Y.X) := by sorry
