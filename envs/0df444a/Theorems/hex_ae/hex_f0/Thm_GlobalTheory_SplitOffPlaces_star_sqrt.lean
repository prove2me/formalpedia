-- Prove2me | Theorems.hex_ae.hex_f0.Thm_GlobalTheory_SplitOffPlaces_star_sqrt
-- name    : GlobalTheory.SplitOffPlaces.star_sqrt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:10:28.774466+00:00
-- url     : https://prove2.me/theorems/aef01c22-ce50-5e1a-93ef-85be203b2a11
-- title:
--   Split Off Places: star sqrt
-- statement:
--   The Split Off Places construction uses the star sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemNotMem.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemNotMem.lean#L35-L42

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_ad.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemNotMem
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.SplitOffPlaces
open Formalism.L2.Col Formalism.HermitianLatticesTheory

theorem GlobalTheory.SplitOffPlaces.star_sqrt (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by sorry
