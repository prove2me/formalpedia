-- Prove2me | Theorems.hex_cc.hex_b9.Thm_GlobalTheory_LocalInvEta_not_subOrQuot
-- name    : GlobalTheory.LocalInvEta.not_subOrQuot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:46:41.453484+00:00
-- url     : https://prove2.me/theorems/ccb98b6b-c1f4-5f21-8ff1-56f7e76b64fa
-- title:
--   Local Inv Eta: not sub Or Quot
-- statement:
--   The Local Inv Eta construction uses the not sub Or Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoLocalInvariantsEverywhere.lean#L29-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoLocalInvariantsEverywhere.lean#L29-L93

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_b7.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalInvariantsMatchSemisimpleStatement
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RootsCharpolySmulMatrix
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
import Definitions.hex_f4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularDefinite
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyFactorizationSemisimpleStatement
import Definitions.hex_37.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariantsStatement
import Definitions.hex_dd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0TateDualNoInvariantsStatement
import Definitions.hex_38.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NoLocalInvariantsEverywhere
import Theorems.hex_17.hex_fe.Thm_GlobalTheory_LocalInv_not_subOrQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
open GlobalTheory GlobalTheory.LocalInvEta
open GlobalTheory.LocalInv GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts Matrix
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)

theorem GlobalTheory.LocalInvEta.not_subOrQuot (eig : Eig N A) (hT : GlobalTheory.IndefiniteRowSideFullHecke.TemperedRepresentations.Tempered N A) (hLG : LocalGlobalEta N A)
    (hL : EigLaws N A eig) (hA : EigAway N A eig) (hAb : EigAbove N A eig) (hS : TemperedSizes N A eig)
    (hη : EtaType N A) (hW : WeightRegular N A) (i : N.Loc) (x : N.X i) (π : A.CG R.r)
    (hx : HasParamX N A i x [⟨R.r, π, 1⟩]) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i))
    (hρ : IsRankPart N i x ρ) (w : PlE H) (j : ℕ) :
    ¬ SubOrQuot N i ρ (N.chi i 1 * eps N i ^ j) w := by sorry
