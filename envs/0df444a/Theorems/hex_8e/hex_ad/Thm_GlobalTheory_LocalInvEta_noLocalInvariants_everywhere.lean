-- Prove2me | Theorems.hex_8e.hex_ad.Thm_GlobalTheory_LocalInvEta_noLocalInvariants_everywhere
-- name    : GlobalTheory.LocalInvEta.noLocalInvariants_everywhere
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T20:46:18.281673+00:00
-- url     : https://prove2.me/theorems/8ead272d-2ff9-58c4-87a2-227e14a47813
-- title:
--   Local Inv Eta: no Local Invariants everywhere
-- statement:
--   The Local Inv Eta construction uses the no Local Invariants everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoLocalInvariantsEverywhere.lean#L129-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NoLocalInvariantsEverywhere.lean#L129-L143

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

theorem GlobalTheory.LocalInvEta.noLocalInvariants_everywhere : ∀ (D : D7) (T : WDTie D.nd D.naut), Formalism.MainNotions.SumRepresentations.tie0 D → Formalism.MainNotions.SumRepresentations.adm2 D → Formalism.MainNotions.SumRepresentations.adm5 D → Formalism.MainNotions.SumRepresentations.adm7 D → MuInt D.nd D.naut → GlobalTheory.LocalInv.GoodCuspidal D.nd D.naut → GlobalTheory.LocalInv.EigAway D.nd D.naut T.eig → GlobalTheory.LocalInv.EigAbove D.nd D.naut T.eig → Formalism.MainNotions.SumRepresentations.CuspidalGaloisUnramified D := by sorry
