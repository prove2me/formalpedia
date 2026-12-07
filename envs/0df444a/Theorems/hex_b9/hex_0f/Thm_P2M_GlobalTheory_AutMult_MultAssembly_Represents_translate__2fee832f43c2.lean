-- Prove2me | Theorems.hex_b9.hex_0f.Thm_P2M_GlobalTheory_AutMult_MultAssembly_Represents_translate__2fee832f43c2
-- name    : P2M_GlobalTheory_AutMult_MultAssembly_Represents_translate__2fee832f43c2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:54:45.62986+00:00
-- url     : https://prove2.me/theorems/b90fab37-22d6-5995-bc0a-5b6b563ca78c
-- title:
--   P2 M Global Theory Aut Mult Mult Assembly Represents translate  2fee832f43c2: P2 M Global Theory Aut Mult Mult Assembly Represents translate  2fee832f43c2
-- statement:
--   The P2 M Global Theory Aut Mult Mult Assembly Represents translate  2fee832f43c2 construction uses the P2 M Global Theory Aut Mult Mult Assembly Represents translate  2fee832f43c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspidalMultiplicityEqDiscreteSeriesModelMaps.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspidalMultiplicityEqDiscreteSeriesModelMaps.lean#L71-L74

import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_ba.hex_97.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RadfordShufflePolynomialHolds
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_bb.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniqueIntertwiner
import Definitions.hex_ef.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAllMaps
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalMultiplicityEqDiscreteSeriesModelMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.MultAssembly
open GlobalTheory.CuspMult
variable {D : D7} {θ : D.what₂.Tau → (TensorProduct D.host.F (Ainf D.host.F) D.host.E →+* ℂ)} {V : HSp D}
  {S : D.what₂.Tau → SPar} {M : DSModel V S}
variable (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable {μ}

theorem P2M_GlobalTheory_AutMult_MultAssembly_Represents_translate__2fee832f43c2 (g : GfC V) {Φ Φ' : ContinuousMultilinearMap ℂ M.H (DividedPowerChartLift V μ)} {T : MMap M}
    (h : Represents μ Φ T) (h' : ∀ y, Φ' y = RG V μ (g : GA D V) (Φ y)) : Represents μ Φ' (finRep M g T) := by sorry

alias «GlobalTheory».«AutMult».«MultAssembly».«Represents».«translate'» := P2M_GlobalTheory_AutMult_MultAssembly_Represents_translate__2fee832f43c2
