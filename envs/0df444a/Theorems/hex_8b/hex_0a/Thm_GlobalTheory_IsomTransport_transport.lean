-- Prove2me | Theorems.hex_8b.hex_0a.Thm_GlobalTheory_IsomTransport_transport
-- name    : GlobalTheory.IsomTransport.transport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:54:26.812725+00:00
-- url     : https://prove2.me/theorems/8b0a26ec-9117-5177-bc8c-fb90bb4d0034
-- title:
--   Isom Transport: transport
-- statement:
--   The Isom Transport construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabIffLoc.lean#L81-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabIffLoc.lean#L81-L100

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicUnitarySupportedAtFinitePlaceEqLocalUnitar
import Definitions.hex_bb.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalMatrixDoubleCosetOfElementaryDivisors
import Definitions.hex_18.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabIffLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsomTransport

theorem GlobalTheory.IsomTransport.transport : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E] (hc : CMData F E) (V V' : HSpace E) (v : HeightOneSpectrum (𝓞 F)) (f : AF F ⊗[F] E) (φ : Matrix (Fin V'.rank) (Fin V.rank) (Fv F v ⊗[F] E)) (ψ : Matrix (Fin V.rank) (Fin V'.rank) (Fv F v ⊗[F] E)), IsIdemOf E v f → φ * ψ = 1 → ψ * φ = 1 → (∀ x, x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V v ↔ φ.mulVec x ∈ GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups.latLoc (F := F) V' v) → (Formalism.UG.cT (sigR (Fv F v) hc.sig) φ * JR (Fv F v) V'.gram : Matrix (Fin V.rank) (Fin V'.rank) (Fv F v ⊗[F] E)) * φ = JR (Fv F v) V.gram → ∀ g, Supp hc V f g → ∃ g', Supp hc V' f g' ∧ (locMat hc V' v g').1 = φ * (locMat hc V v g).1 * ψ ∧ (Stab hc V' g' ↔ Stab hc V g) := by sorry
