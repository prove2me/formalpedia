-- Prove2me | Theorems.hex_b8.hex_5b.Thm_Formalism_L2_Fam_ThC_quadruple_sum_map_zero
-- name    : Formalism.L2.Fam.ThC.quadruple_sum_map_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:02:10.290235+00:00
-- url     : https://prove2.me/theorems/b85b74e1-d93a-50db-a223-c8ef50b6dab8
-- title:
--   Th C: quadruple sum map zero
-- statement:
--   The Th C construction uses the quadruple sum map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L76-L78

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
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

theorem Formalism.L2.Fam.ThC.quadruple_sum_map_zero {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {m n : ℕ} (a : Fin m → Fin n → Fin m → Fin n → R)
    (y : Matrix (Fin m) (Fin n) R) (h : ∀ k l, f (y k l) = 0) : f (∑ i, ∑ j, ∑ k, ∑ l, a i j k l * y k l) = 0 := by sorry
