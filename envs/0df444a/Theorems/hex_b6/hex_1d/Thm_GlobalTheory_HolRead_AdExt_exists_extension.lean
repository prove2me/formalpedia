-- Prove2me | Theorems.hex_b6.hex_1d.Thm_GlobalTheory_HolRead_AdExt_exists_extension
-- name    : GlobalTheory.HolRead.AdExt.exists_extension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T19:24:02.102599+00:00
-- url     : https://prove2.me/theorems/b61d051a-4935-5e52-b498-9e6b1c00a1e8
-- title:
--   Ad Ext: exists extension
-- statement:
--   The Ad Ext construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFormFrameExpansion.lean#L177-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicFormFrameExpansion.lean#L177-L294

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionTorusEquivariantOrthonormalFramesStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativStatement
import Definitions.hex_8f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameUnitCorrespondenceStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_b6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFormFrameExpansion
import Theorems.hex_6a.hex_f3.Thm_GlobalTheory_HolRead_TorusExt_exists_extension
import Theorems.hex_d0.hex_5a.Thm_GlobalTheory_UnitaryLieComplexification_exists_extension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT GlobalTheory.HolRead
open GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.AdExt
variable {D : D7} {θ : InfFam D} {V : HSp D}

theorem GlobalTheory.HolRead.AdExt.exists_extension (D : D7) (θ : InfFam D) (V : HSp D) (r : ℕ) (hr : V.rank = r) (X : Data D.host.E r)
    (x : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ) (w : D.what₂.Tau → Fin V.rank → ℤ)
    (la : ReciprocityTheory.ChartRestriction.G.FD.Wt X.Ψ r) (φ : GA D V → ℂ) (hθ : IsInfFam θ) (hM : ModelOf V hr X)
    (hx : NegFirst V X.p0 x)
    (hw : ∀ (ρ : D.what₂.Tau) (τ : X.Ψ), τ.1 = tauE D ρ → ∀ c : Fin V.rank, la τ (Fin.cast hr c) = w ρ c)
    (hφ : IsHolFor θ V x w φ) (g : GA D V) :
    ∃ Q : Frame X.Ψ r → ℂ, DifferentiableOn ℂ Q X.dom ∧
      (∀ y ∈ X.dom, ∀ b ∈ Bor X.Ψ r, Q (rmul y b) = bchar la b * Q y) ∧
      ∀ u ∈ GinfC V, ∀ y, FrIs θ V hr X x u y → Q y = φ (g * u) := by sorry
