-- Prove2me | Theorems.hex_ce.hex_d9.Thm_PositivityTheory_SecR_Hladr_coe_units_prod_zpow_hlc
-- name    : PositivityTheory.SecR.Hladr.coe_units_prod_zpow_hlc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:00:38.851731+00:00
-- url     : https://prove2.me/theorems/ced9cce1-4a43-5770-bde3-f64f4e28c8e4
-- title:
--   Hladr: coe units prod zpow hlc
-- statement:
--   The Hladr construction uses the coe units prod zpow hlc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/LAdicHeckeDeRham/LAdicHeckeFields/Reduce.lean#L95-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HeckeCharacterDeRham/DeRhamHeckeResults/LAdicHeckeDeRham/LAdicHeckeFields/Reduce.lean#L95-L100

import Mathlib
import Definitions.hex_03.hex_5d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_LocalComparison_CoeNeTo6
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_2a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasPeriods
import Definitions.hex_83.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtension
import Definitions.hex_ec.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLubinTateCharacterUnitaryStatement
import Definitions.hex_47.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGaloisEmbeddingExtensionStatement
import Definitions.hex_f4.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsTer
import Definitions.hex_23.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeRhamRankLubinTateLineStatement
import Definitions.hex_6b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCharacterArtinCompatStatement
import Definitions.hex_02.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenUnitSubgroupKerStatement
import Definitions.hex_43.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisOpenSubgroupLocalUnitsStatement
import Definitions.hex_98.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterFiniteExtensionStatement
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedStatement
import Definitions.hex_ba.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalCharacterInducedTiedSixStatement
import Definitions.hex_2b.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharactersDeRhamJumpZeroStatement
import Definitions.hex_e1.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniqueEmbeddingExtensionStatement
import Definitions.hex_dc.hex_ce.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_LAdicHeckeDeRham_LAdicHeckeFields_Reduce
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge
open scoped Classical
open PositivityTheory PositivityTheory.SecR PositivityTheory.SecR.Hladr

theorem PositivityTheory.SecR.Hladr.coe_units_prod_zpow_hlc {ι' G : Type} [Fintype ι'] [Group G] {K L : Type} [Field K] [Field L]
    (f : K →+* L) (lam : ι' → G →* Kˣ) (m : ι' → ℤ) (g : G) :
    f (((∏ j, lam j ^ m j) g : Kˣ) : K) = ∏ j, f ((lam j g : Kˣ) : K) ^ m j := by sorry
