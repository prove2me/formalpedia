-- Prove2me | Theorems.hex_ca.hex_b6.Thm_GlobalTheory_TrPhiOK_phiOK_of
-- name    : GlobalTheory.TrPhiOK.phiOK_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:44:44.382692+00:00
-- url     : https://prove2.me/theorems/cab6a27d-b6cd-5184-a8da-f28d27333ad4
-- title:
--   Tr Phi OK: phi OK of
-- statement:
--   The Tr Phi OK construction uses the phi OK of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalStableOrbitalIntegralsWellDefined.lean#L22-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LocalStableOrbitalIntegralsWellDefined.lean#L22-L56

import Mathlib
import Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHasCls
import Definitions.hex_92.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TorusElementCharpolyRegularCentralizerStatement
import Definitions.hex_5b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormClassesIffConjUnitaryTorusEllipticElementsStatement
import Definitions.hex_64.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryTorusNormClassesAtAllPlacesStatement
import Definitions.hex_00.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryTorusEquivCentralizerWithMeasureStatement
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_50.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ArchimedeanUnitaryGroupStabilisersUnimodular
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocalUnitaryGroupStabilizersUnimodularFinitePlac
import Definitions.hex_6c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalStableOrbitalIntegralsWellDefined
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Polynomial NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots GlobalTheory.TrEll
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH diagH)
open scoped TensorProduct ComplexConjugate Matrix
noncomputable section
open GlobalTheory GlobalTheory.TrPhiOK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {r n : ℕ}
  {P : PPol σ r} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.TrPhiOK.phiOK_of (hσ : IsCMExt F E σ) (hJ : IsHermND σ J) (k : Type) [Field k] [Algebra F k] [TopologicalSpace k]
    [IsTopologicalRing k] [T2Space k] [LocallyCompactSpace (HA k σ J)] [SecondCountableTopology (HA k σ J)]
    [T2Space (HA k σ J)] (hfin : Finite (Cls P k))
    (hU : ∀ μ : Measure (HA k σ J), μ.IsHaarMeasure → μ.IsMulRightInvariant)
    (hpr : ∀ g : HA k σ J, IsRegSS (matHom k σ J g).1 → IsProperOrbit (cent g) g)
    (μ : Measure (HA k σ J)) (dt : Measure (Tor P k)) (f : HA k σ J → ℂ) [hμ : μ.IsHaarMeasure]
    [hdt : dt.IsHaarMeasure] (hf : Continuous f) (hc : HasCompactSupport f) : PhiOK (J := J) μ dt f := by sorry
