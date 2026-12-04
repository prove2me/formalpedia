-- Prove2me | Theorems.hex_b9.hex_21.Thm_GlobalTheory_LocConst_real_map_KO
-- name    : GlobalTheory.LocConst.real_map_KO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:17:22.424376+00:00
-- url     : https://prove2.me/theorems/b92121e9-686c-5137-ad86-86043b961a20
-- title:
--   Loc Const: real map KO
-- statement:
--   The Loc Const construction uses the real map KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentUnipotentIntegralVanishSplitPlace.lean#L146-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TypeIdempotentUnipotentIntegralVanishSplitPlace.lean#L146-L153

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentConstantTermVanishStatement
import Definitions.hex_fa.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsParabolicIsotropicFlagStabilizerSplitPlaceStatement
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_d3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeIdempotentUnipotentIntegralVanishSplitPlace
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Mult Formalism.MainNotions.S
open MeasureTheory IsDedekindDomain NumberField GlobalTheory.AdelicU GlobalTheory.Cusp GlobalTheory.Orb
open GlobalTheory.AutomorphicL2Unitary (starFn)
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (HypH)
open GlobalTheory.IndefiniteRowSideFullHecke.ConstantTermVanishing
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocConst
open ValuativeRel GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} {v : HeightOneSpectrum (𝓞 F)}

theorem GlobalTheory.LocConst.real_map_KO (s : SplitAt σ J L v) (μ : Measure (GLoc σ J v)) :
    (Measure.map s.equiv μ).real (GlobalTheory.SplitWeil.KO (Fv F v) (Fin n) : Set (GL (Fin n) (Fv F v))) =
      μ.real (stabLoc σ J L v : Set (GLoc σ J v)) := by sorry
