-- Prove2me | Theorems.hex_5b.hex_30.Thm_GlobalTheory_DatTransport_tr_injective
-- name    : GlobalTheory.DatTransport.tr_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:46:40.125691+00:00
-- url     : https://prove2.me/theorems/5b30e316-5525-56e3-99b4-5016f1fe45e5
-- title:
--   Dat Transport: tr injective
-- statement:
--   The Dat Transport construction uses the tr injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L120-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumInvarianceSupportTransportFrames.lean#L120-L123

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
variable {D : D7} {X : Fields} (s : Seam D X)

theorem GlobalTheory.DatTransport.tr_injective {n : ℕ} : Function.Injective (fun (x : Sp X.E n) (i : Fin n) => s.iE (x i)) := by sorry
