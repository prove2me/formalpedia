-- Prove2me | Theorems.hex_7c.hex_34.Thm_Formalism_L2_Fam_ThC_map_aff
-- name    : Formalism.L2.Fam.ThC.map_aff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:53:00.545792+00:00
-- url     : https://prove2.me/theorems/7c349140-ba9b-5f52-979e-3223128845bd
-- title:
--   Th C: map aff
-- statement:
--   The Th C construction uses the map aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCD.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCD.lean#L25-L30

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Fam.ThC.map_aff {E R S : Type} [CommRing E] [CommRing R] [CommRing S] (i : E →+* R) (f : R →+* S) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) E) (P : Matrix (Fin n) (Fin m) E) (Q : Matrix (Fin m) (Fin m) E) (x : Matrix (Fin n) (Fin n) R) :
    (M.map i * x * P.map i + Q.map i).map f = M.map (f.comp i) * x.map f * P.map (f.comp i) + Q.map (f.comp i) := by sorry
