-- Prove2me | Theorems.hex_65.hex_4c.Thm_GlobalTheory_T_isGenFam_revInv_subfamily
-- name    : GlobalTheory.T.isGenFam_revInv_subfamily
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:49:49.479245+00:00
-- url     : https://prove2.me/theorems/654c99a1-8526-43aa-97a8-d9c7e947adf5
-- title:
--   T: is Gen Fam rev Inv subfamily
-- statement:
--   The T construction uses the is Gen Fam rev Inv subfamily property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsGenFamRevInvSubfamilyStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsGenFamRevInvSubfamilyStatement.lean#L10-L11

import Mathlib
import Definitions.hex_52.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamRevInvSubfamily
import Mathlib
import Definitions.hex_8b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ColFlags
import Definitions.hex_e5.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GenUIsGenFam
import Definitions.hex_2d.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsGenFamRevInvSubfamilyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.GenFl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isGenFam_revInv_subfamily : ∀ (Ω G : Type) [Field Ω] [Field G] [Algebra Ω G] (S : Type) [Finite S] (r : S → ℕ) (u : ∀ s, Matrix (Fin (r s)) (Fin (r s)) G) (P : S → Prop) [DecidablePred P], IsGenFam Ω G u → IsGenFam Ω G (fun s => if P s then revInv (u s) else u s) := by sorry
