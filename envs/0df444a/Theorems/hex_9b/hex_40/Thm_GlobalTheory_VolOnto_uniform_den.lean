-- Prove2me | Theorems.hex_9b.hex_40.Thm_GlobalTheory_VolOnto_uniform_den
-- name    : GlobalTheory.VolOnto.uniform_den
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:05.730955+00:00
-- url     : https://prove2.me/theorems/9b4007bd-cf04-5f66-88f6-4d656b48e867
-- title:
--   Vol Onto: uniform den
-- statement:
--   The Vol Onto construction uses the uniform den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixHomLatticeLeSpanIdealHomImage.lean#L115-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixHomLatticeLeSpanIdealHomImage.lean#L115-L146

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]

theorem GlobalTheory.VolOnto.uniform_den (P : HeightOneSpectrum O) {M : Type} [AddCommGroup M] [Module O M]
    (N : Submodule O M) (hN : N.FG) (l : M →ₗ[O] E)
    (h : ∀ n ∈ N, ∃ s : O, s ∉ P.asIdeal ∧ ∃ r : O, algebraMap O E s * l n = algebraMap O E r) :
    ∃ s : O, s ∉ P.asIdeal ∧ ∀ n ∈ N, ∃ r : O, algebraMap O E s * l n = algebraMap O E r := by sorry
