-- Prove2me | Theorems.hex_53.hex_7d.Thm_GlobalTheory_LocalInvEta_etaType_of_tie
-- name    : GlobalTheory.LocalInvEta.etaType_of_tie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:46:32.212518+00:00
-- url     : https://prove2.me/theorems/537dc1ce-b55c-5fea-90ea-aefb13f23e17
-- title:
--   Local Inv Eta: eta Type of tie
-- statement:
--   The Local Inv Eta construction uses the eta Type of tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoLocalInvariantsEverywhere.lean#L120-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoLocalInvariantsEverywhere.lean#L120-L125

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

theorem GlobalTheory.LocalInvEta.etaType_of_tie (D : D7) (h : Formalism.MainNotions.SumRepresentations.tie0 D) : EtaType D.nd D.naut := by sorry
