-- Prove2me | Theorems.hex_8e.hex_48.Thm_GlobalTheory_ChainPeriod_isIso_genRes_smulHom_of_root
-- name    : GlobalTheory.ChainPeriod.isIso_genRes_smulHom_of_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T03:41:15.178658+00:00
-- url     : https://prove2.me/theorems/8e48d327-1f5e-550b-ae2e-5803de0e2837
-- title:
--   Chain Period: is Iso gen Res smul Hom of root
-- statement:
--   The Chain Period construction uses the is Iso gen Res smul Hom of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkChainPeriodicRelation.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkChainPeriodicRelation.lean#L23-L36

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a2.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveCompositionStatement
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkAdditiveExtensionStatement
import Definitions.hex_65.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScalingStatement
import Definitions.hex_48.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFrobeniusScalingStatement
import Definitions.hex_f8.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkPresentationInvariantStatement
import Definitions.hex_24.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkChainPeriodicRelation
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ChainPeriod
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ} [Fact p.Prime] [CharZero O]
  {B : Vert.Model O}

theorem GlobalTheory.ChainPeriod.isIso_genRes_smulHom_of_root (E : B.X.Modules) {π : Γ(B.X, ⊤)} (h : IsRootOfP p π (p - 1)) :
    IsIso (B.genRes.map (smulHom E π)) := by sorry
