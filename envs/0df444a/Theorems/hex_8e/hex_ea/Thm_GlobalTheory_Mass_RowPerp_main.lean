-- Prove2me | Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
-- name    : GlobalTheory.Mass.RowPerp.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:52:12.818239+00:00
-- url     : https://prove2.me/theorems/8eea973e-911b-5d02-8824-262601ad9d61
-- title:
--   Row Perp: main
-- statement:
--   The Row Perp construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemOfPerpPerp.lean#L245-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemOfPerpPerp.lean#L245-L297

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_43.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemOfPerpPerp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowPerp

theorem GlobalTheory.Mass.RowPerp.main : ∀ (D : D7) (u : D.what₂.Word), letI := D.host.cmStar; ∀ F0 : FlagG (VS D) D.R.rS ((Lat.Tu D u : ℕ) : D.host.E), F0.e = D.sp.hypE → F0.z = D.zmOf u → (PD (D.sp.X 0).hT ∧ Module.finrank D.host.E (D.sp.X 0).V = D.R.k) ∧ ∀ Λ : Cnt.LatV D, IsRowLat D F0 Λ → IsIntLat (D.sp.X 0).hT (Lat.L0X D Λ (lf D F0)) ∧ Nonempty ((↥(dual (D.sp.X 0).hT (Lat.L0X D Λ (lf D F0))) ⧸ (Lat.L0X D Λ (lf D F0)).comap (dual (D.sp.X 0).hT (Lat.L0X D Λ (lf D F0))).subtype) ≃ₗ[𝓞 D.host.E] (𝓞 D.host.E ⧸ Ideal.span {((Lat.Tu D u : ℕ) : 𝓞 D.host.E)})) := by sorry
