-- Prove2me | Theorems.hex_6d.hex_a7.Thm_GlobalTheory_UnipLevi_comm_of
-- name    : GlobalTheory.UnipLevi.comm_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:00:17.9544+00:00
-- url     : https://prove2.me/theorems/6da7c2f6-e51d-5739-a83a-7f0b2beaa614
-- title:
--   Unip Levi: comm of
-- statement:
--   The Unip Levi construction uses the comm of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L425-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnipotentLeviMatrixActionIdentity.lean#L425-L432

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_18.hex_00.Thm_Formalism_FrobeniusOrbits_Principal_comm_of
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]

theorem GlobalTheory.UnipLevi.comm_of {D : D7} (V : HSp D) (a m g : GA D V) (M Mi Ai : Matrix (Fin V.rank) (Fin V.rank) (AF D.host.F ⊗[D.host.F] D.host.E))
    (hm : (matHom V m).1 = M) (hMMi : M * Mi = 1) (hAAi : (matHom V a).1 * Ai = 1)
    (hcomm : (matHom V a).1 * M * Ai * Mi = 1 + ((matHom V g).1 - 1)) : g = a * m * a⁻¹ * m⁻¹ := by sorry
