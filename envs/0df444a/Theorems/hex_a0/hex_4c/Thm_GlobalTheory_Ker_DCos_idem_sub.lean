-- Prove2me | Theorems.hex_a0.hex_4c.Thm_GlobalTheory_Ker_DCos_idem_sub
-- name    : GlobalTheory.Ker.DCos.idem_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:10.433245+00:00
-- url     : https://prove2.me/theorems/a04ccd32-ef6a-5b6d-9175-4908abd35588
-- title:
--   DCos: idem sub
-- statement:
--   The DCos construction uses the idem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L308-L316
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsDvdCoprimeMulPow.lean#L308-L316

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_99.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsDvdCoprimeMulPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker
open GlobalTheory.SW hiding Level
open GlobalTheory.Dict (hx pv)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped TensorProduct ComplexConjugate Real Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.DCos
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {k : ℕ}

theorem GlobalTheory.Ker.DCos.idem_sub {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') {ε : R}
    {m : Matrix (Fin k) (Fin k) R} {i j : Fin k} (h : ε * (m - 1) i j = 0) :
    φ ε * φ (m i j) = φ ε * (1 : Matrix (Fin k) (Fin k) R') i j := by sorry
