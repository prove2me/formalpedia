-- Prove2me | Theorems.hex_86.hex_77.Thm_P2M_Formalism_IndefR_TopMult_comm_GinfC_GfC__0d3615197af2
-- name    : P2M_Formalism_IndefR_TopMult_comm_GinfC_GfC__0d3615197af2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:18:57.531572+00:00
-- url     : https://prove2.me/theorems/867784d9-9c04-5ac9-977b-33081d1ef5b3
-- title:
--   P2 M Formalism Indef R Top Mult comm Ginf C Gf C  0d3615197af2: P2 M Formalism Indef R Top Mult comm Ginf C Gf C  0d3615197af2
-- statement:
--   The P2 M Formalism Indef R Top Mult comm Ginf C Gf C  0d3615197af2 construction uses the P2 M Formalism Indef R Top Mult comm Ginf C Gf C  0d3615197af2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L32-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/TopMult.lean#L32-L39

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_TopMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.TopMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}

theorem P2M_Formalism_IndefR_TopMult_comm_GinfC_GfC__0d3615197af2 : ∀ a ∈ GinfC V, ∀ b ∈ GfC V, a * b = b * a := by sorry

alias «Formalism».«IndefR».«TopMult».«comm_GinfC_GfC'» := P2M_Formalism_IndefR_TopMult_comm_GinfC_GfC__0d3615197af2
