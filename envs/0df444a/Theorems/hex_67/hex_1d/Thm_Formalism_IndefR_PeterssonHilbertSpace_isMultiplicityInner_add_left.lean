-- Prove2me | Theorems.hex_67.hex_1d.Thm_Formalism_IndefR_PeterssonHilbertSpace_isMultiplicityInner_add_left
-- name    : Formalism.IndefR.PeterssonHilbertSpace.isMultiplicityInner_add_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T10:14:01.240674+00:00
-- url     : https://prove2.me/theorems/671d880e-8171-573f-b4a5-0a77f7a8f7ab
-- title:
--   Petersson Hilbert Space: is Multiplicity Inner add left
-- statement:
--   The Petersson Hilbert Space construction uses the is Multiplicity Inner add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PeterssonHilbertSpace.lean#L76-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/PeterssonHilbertSpace.lean#L76-L82

import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult
open scoped TensorProduct ContDiff InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.PeterssonHilbertSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
variable (M : DSModel V S) (μ : Measure (GA D V)) (𝓕 : Set (GA D V))

theorem Formalism.IndefR.PeterssonHilbertSpace.isMultiplicityInner_add_left {T T' T'' : MMap M} {a b : ℂ} (h : IsMultIP M μ 𝓕 T T'' a)
    (h' : IsMultIP M μ 𝓕 T' T'' b) : IsMultIP M μ 𝓕 (T + T') T'' (a + b) := by sorry
