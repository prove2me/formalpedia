-- Prove2me | Theorems.hex_79.hex_1c.Thm_GlobalTheory_T_exists_pel_reduction_lie_multiplicity
-- name    : GlobalTheory.T.exists_pel_reduction_lie_multiplicity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:31:07.574731+00:00
-- url     : https://prove2.me/theorems/791c8526-e8ee-5f38-8208-37bd5d2fe07d
-- title:
--   T: exists pel reduction lie multiplicity
-- statement:
--   The T construction uses the exists pel reduction lie multiplicity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPelReductionLieMultiplicityStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPelReductionLieMultiplicityStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicity
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicityStatement
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_pel_reduction_lie_multiplicity : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (T : Formalism.L2.Pj.CDVR) (t : SAB H (Sp T.V)) (P : PELUnif (maximalIdeal T.V) t), ∃ Q : PAT H (Sp T.V), (∀ (F : Type) [Field F] [IsAlgClosed F] (f : T.V →+* F), Function.Injective f → ∀ (τ : 𝓞 E →+* F) (N : ℕ), LieMult t.act (spMap f) τ N → ∃ n, LieMult Q.t.act (spMap f) τ n ∧ n + Module.finrank (𝓞 E) P.D.toPre.X = N) ∧ ∀ (k : Type) [Field k] (r : T.V →+* k), IsLocalHom r → IsAbPart t.G (spMap r) Q.t.G (spMap r) := by sorry
