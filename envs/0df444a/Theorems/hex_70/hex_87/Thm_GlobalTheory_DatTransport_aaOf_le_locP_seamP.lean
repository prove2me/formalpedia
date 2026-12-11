-- Prove2me | Theorems.hex_70.hex_87.Thm_GlobalTheory_DatTransport_aaOf_le_locP_seamP
-- name    : GlobalTheory.DatTransport.aaOf_le_locP_seamP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:45:31.384631+00:00
-- url     : https://prove2.me/theorems/7087abd2-a88e-5d0c-ab5b-b6f5e4fdb0a6
-- title:
--   Dat Transport: aa Of le loc P seam P
-- statement:
--   The Dat Transport construction uses the aa Of le loc P seam P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L140-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L140-L157

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DatTransport
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.DatTransport.aaOf_le_locP_seamP (cc : Ideal (𝓞 D.host.K)) (Q : HeightOneSpectrum (𝓞 X.E))
    (h : Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (Submodule.span (𝓞 X.E) {r | ∃ c ∈ cc, ∃ t ∈ D.host.AA0,
      r = s.iE.symm ((((c : 𝓞 D.host.K) : D.host.K) : D.host.E) * t)}) = Formalism.HermitianLatticesTheory.localization₂ Q.asIdeal (1 : Submodule (𝓞 X.E) X.E)) :
    Formalism.L2.PairingIndexBounds.F.aaOf D cc ≤ Formalism.HermitianLatticesTheory.localization₂ (seamP s Q).asIdeal (1 : Submodule (𝓞 D.host.E) D.host.E) := by sorry
