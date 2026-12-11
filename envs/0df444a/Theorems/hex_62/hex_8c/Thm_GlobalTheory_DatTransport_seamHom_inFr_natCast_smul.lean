-- Prove2me | Theorems.hex_62.hex_8c.Thm_GlobalTheory_DatTransport_seamHom_inFr_natCast_smul
-- name    : GlobalTheory.DatTransport.seamHom_inFr_natCast_smul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:40:38.139182+00:00
-- url     : https://prove2.me/theorems/628c9561-4832-5ba0-816e-670041fe62be
-- title:
--   Dat Transport: seam Hom in Fr nat Cast smul
-- statement:
--   The Dat Transport construction uses the seam Hom in Fr nat Cast smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L223-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L223-L231

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_75.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumInvarianceSupportTransportFrames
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
variable {D : D7} {X : Fields} (s : Seam D X) {a b : ℕ}

theorem GlobalTheory.DatTransport.seamHom_inFr_natCast_smul (f : (Fin a → D.host.E) ≃ₗ[D.host.E] (Fin a → D.host.E))
    (f' : (Fin b → D.host.E) ≃ₗ[D.host.E] (Fin b → D.host.E)) (c : ℕ) (w : HomE D.host.E a b) :
    seamHom s (inFr f f' ((c : 𝓞 D.host.E) • w)) = (c : 𝓞 X.E) • seamHom s (inFr f f' w) := by sorry
