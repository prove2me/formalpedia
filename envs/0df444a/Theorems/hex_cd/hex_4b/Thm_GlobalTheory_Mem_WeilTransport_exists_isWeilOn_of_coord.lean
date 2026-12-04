-- Prove2me | Theorems.hex_cd.hex_4b.Thm_GlobalTheory_Mem_WeilTransport_exists_isWeilOn_of_coord
-- name    : GlobalTheory.Mem.WeilTransport.exists_isWeilOn_of_coord
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:02:26.136499+00:00
-- url     : https://prove2.me/theorems/cd4b929e-42e8-5cc6-af10-38d10c41711d
-- title:
--   Weil Transport: exists is Weil On of coord
-- statement:
--   The Weil Transport construction uses the exists is Weil On of coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsWeilOnOfCoord.lean#L101-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIsWeilOnOfCoord.lean#L101-L166

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_1a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumEqTraceOriented
import Definitions.hex_b4.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenKer
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilTransport
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.Mem.WeilTransport.exists_isWeilOn_of_coord {S T V W : HSp D} {E : WO S T ≃+ WA V W} (hE : IsCoord S T V W E)
    {ψ : AddChar (AF D.host.F) ℂ} {χS χT χ χ' : IdC D} {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
    (H : IsWeilDatumO ψ S T χS χT om) (j : GA D V × GA D W →* GA D S × GA D T) (hj : Continuous j)
    (hact : ∀ g h x, E (actO S T (j (g, h)).1 (j (g, h)).2 x) = actHom V W g h (E x))
    (hrat : ∀ γ ∈ GQ V, ∀ γ' ∈ GQ W, (j (γ, γ')).1 ∈ GQ S ∧ (j (γ, γ')).2 ∈ GQ T)
    (hsp : ∀ e g h, SuppAt e V g → SuppAt e W h → ∀ x y, IsDetAt e V g x → IsDetAt e W h y →
      ∃ x' y', SuppAt e S (j (g, h)).1 ∧ SuppAt e T (j (g, h)).2 ∧ IsDetAt e S (j (g, h)).1 x' ∧
        IsDetAt e T (j (g, h)).2 y' ∧ splitFacO χS χT x' y' = splitFac V W χ χ' x y) :
    ∃ om', IsWeilOn ψ V W χ χ' om' := by sorry
