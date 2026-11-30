-- Prove2me | Theorems.hex_81.hex_a8.Thm_GlobalTheory_BesselCompare_besChar_eq_valOf
-- name    : GlobalTheory.BesselCompare.besChar_eq_valOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:21:42.319689+00:00
-- url     : https://prove2.me/theorems/81a8ba97-91c9-5187-9517-c44b837c7d88
-- title:
--   Bessel Compare: bes Char eq val Of
-- statement:
--   The Bessel Compare construction uses the bes Char eq val Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L263-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/MemberDatumOfFlagTie.lean#L263-L287

import Mathlib
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_BesselDatum
import Definitions.hex_cc.hex_90.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_BesselPeriodPositionOneEqZero
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData
open scoped TensorProduct
open GlobalTheory GlobalTheory.BesselCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.BesselCompare.besChar_eq_valOf (ψ : AddChar (AF D.host.F) ℂ) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (b : BesDat A B ι)
    (e f : Fin b.ρ → B.V) (z : B.V) (he : b.e = eMat B e) (hz : b.z = co B z)
    (ef : ∀ i j, B.hD (e i) (f j) = if i = j then 1 else 0) (zf : ∀ i, B.hD z (f i) = 0)
    (n : GA D B) (hn : n ∈ NFlag B b.e) : besChar ψ b n = valOf ψ B e f z b.c n := by sorry
