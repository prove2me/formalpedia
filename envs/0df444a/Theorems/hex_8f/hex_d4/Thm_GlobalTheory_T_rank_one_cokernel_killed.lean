-- Prove2me | Theorems.hex_8f.hex_d4.Thm_GlobalTheory_T_rank_one_cokernel_killed
-- name    : GlobalTheory.T.rank_one_cokernel_killed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:27:45.685943+00:00
-- url     : https://prove2.me/theorems/8fd4016a-927b-518e-8ebf-9b8f111101b3
-- title:
--   T: rank one cokernel killed
-- statement:
--   The T construction uses the rank one cokernel killed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneCokernelKilledStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankOneCokernelKilledStatement.lean#L11-L12

import Mathlib
import Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneCokernelKilled
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_df.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneCokernelKilledStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_one_cokernel_killed : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.X.Modules) (hE : GlobalTheory.VB.IsVB E 1) (hE' : GlobalTheory.VB.IsVB E' 1) (ψ : E' ⟶ E) [IsIso (B.genRes.map ψ)] (g : Γ(B.X, ⊤)), IsRootOfP p g p → Kills g (cokernel ψ) → ∃ (F F' : B.X.Modules) (hF : GlobalTheory.VB.IsVB F 1) (hF' : GlobalTheory.VB.IsVB F' 1) (χ : F' ⟶ F) (_ : IsIso (B.genRes.map χ)), IsFrob p (cokernel ψ) (cokernel χ) ∧ (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom χ) hF hF').toFPair p).x 0) = (p : ℚ) • (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom ψ) hE hE').toFPair p).x 0) ∧ (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom χ) hF hF').toFPair p).x' 0) = (p : ℚ) • (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom ψ) hE hE').toFPair p).x' 0) ∧ ((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom χ) hF hF').toFPair p).Dv 0 = (p : ℚ) • ((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom ψ) hE hE').toFPair p).Dv 0 := by sorry
