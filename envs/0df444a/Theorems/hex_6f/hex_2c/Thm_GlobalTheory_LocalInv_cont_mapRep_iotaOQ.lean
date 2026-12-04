-- Prove2me | Theorems.hex_6f.hex_2c.Thm_GlobalTheory_LocalInv_cont_mapRep_iotaOQ
-- name    : GlobalTheory.LocalInv.cont_mapRep_iotaOQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:31:22.252482+00:00
-- url     : https://prove2.me/theorems/6f2cdee4-e717-561c-ad85-654304bf3e15
-- title:
--   Local Inv: cont map Rep iota OQ
-- statement:
--   The Local Inv construction uses the cont map Rep iota OQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContMapRepIotaOQ.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContMapRepIotaOQ.lean#L32-L35

import Mathlib
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c5.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIotaOQOfDataStatement
import Definitions.hex_28.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepDecompositionInducedStatement
import Definitions.hex_db.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGaloisRepInducedMatchesStatement
import Definitions.hex_c8.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContMapRepIotaOQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open GlobalTheory.Pst GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.LocalInv
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.LocalInv.cont_mapRep_iotaOQ (i : N.Loc) {b : ℕ} (τ : G H.E N.Om →* GL (Fin b) (N.O i)) (hτ : Cont N i τ) :
    Continuous (fun g => ((mapRep (iotaOQ N A i) τ g : GL (Fin b) (Qbar (N.l i))) :
      Matrix (Fin b) (Fin b) (Qbar (N.l i)))) := by sorry
