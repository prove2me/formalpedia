-- Prove2me | Theorems.hex_86.hex_81.Thm_GlobalTheory_T_exists_theorem_of_square_semiAbelian_genericAbelian
-- name    : GlobalTheory.T.exists_theorem_of_square_semiAbelian_genericAbelian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:01:35.320318+00:00
-- url     : https://prove2.me/theorems/86811f77-7690-537c-9859-a386985118a6
-- title:
--   T: exists theorem of square semi Abelian generic Abelian
-- statement:
--   The T construction uses the exists theorem of square semi Abelian generic Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTheoremOfSquareSemiAbelianGenericAbelianStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTheoremOfSquareSemiAbelianGenericAbelianStatement.lean#L10-L11

import Mathlib
import Definitions.hex_24.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTheoremOfSquareSemiAbelianGenericAbelian
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTheoremOfSquareSemiAbelianGenericAbelianStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_theorem_of_square_semiAbelian_genericAbelian : ∀ (R' : Type) [CommRing R'] [IsDomain R'] [IsNoetherianRing R'] [IsIntegrallyClosed R'] [IsLocalRing R'] (G' : Over (Sp R')) [GrpObj G'], IsSemiAbelian G' → IsAbelianScheme ((Over.pullback (jK R')).obj G') → ∀ N : LB G'.left, N.IsLB → ∀ a : 𝟙_ (Over (Sp R')) ⟶ G', ∃ t : LB.Gen (LB.LinComb N (K := Fin 3) ![(𝟙 G' * (toUnit G' ≫ a)).left, (𝟙 G' * (toUnit G' ≫ a⁻¹)).left, 𝟙 G'.left] ![1, 1, -2]), t.IsGen := by sorry
