-- Prove2me | Theorems.hex_d9.hex_7c.Thm_GlobalTheory_Concat_gen_coker
-- name    : GlobalTheory.Concat.gen_coker
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:00.373496+00:00
-- url     : https://prove2.me/theorems/d97cc027-5c08-5260-afaa-72c036123abd
-- title:
--   Concat: gen coker
-- statement:
--   The Concat construction uses the gen coker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoShortExactCompatible.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericIsoShortExactCompatible.lean#L21-L28

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_97.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesRankAdd
import Definitions.hex_1e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagConcatenationExtensionStatement
import Definitions.hex_8d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactPairChernRelationStatement
import Definitions.hex_28.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassIsoInvariantStatement
import Definitions.hex_57.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairMorphismCompatibilityStatement
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoShortExactCompatible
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
noncomputable section
open GlobalTheory GlobalTheory.Concat

theorem GlobalTheory.Concat.gen_coker {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Z : GlobalTheory.Vert.Model O} {F E F' E' : Z.X.Modules} (ι : F ⟶ E) (ι' : F' ⟶ E')
    (γ : Z.GenIso F F') (φ : Z.GenIso E E')
    (h : γ.hom ≫ Z.genRes.map ι' = Z.genRes.map ι ≫ φ.hom) :
    ∃ χ : Z.GenIso (cokernel ι) (cokernel ι'),
      Z.genRes.map (cokernel.π ι) ≫ χ.hom = φ.hom ≫ Z.genRes.map (cokernel.π ι') := by sorry
