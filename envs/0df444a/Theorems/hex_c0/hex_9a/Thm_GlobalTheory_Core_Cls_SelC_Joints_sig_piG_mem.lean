-- Prove2me | Theorems.hex_c0.hex_9a.Thm_GlobalTheory_Core_Cls_SelC_Joints_sig_piG_mem
-- name    : GlobalTheory.Core.Cls.SelC.Joints.sig_piG_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T12:57:13.964472+00:00
-- url     : https://prove2.me/theorems/c09a435e-879f-5f3e-9c3b-0051cad14057
-- title:
--   Joints: sig pi G mem
-- statement:
--   The Joints construction uses the sig pi G mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TrueColumnTupleTrivialEqOne.lean#L174-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TrueColumnTupleTrivialEqOne.lean#L174-L178

import Mathlib
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_75.hex_a0.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSym
import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_43.hex_99.Def_Formalism_LocalToGlobal_GroupLattices_StdSubAtOfRing
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_97.hex_b8.Def_Formalism_LocalToGlobal_HilbertRowConditions_TiedEMt
import Definitions.hex_f5.hex_3b.Def_Formalism_LocalToGlobal_KernelLattices_FirstKernelLawReading
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_d5.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KerChTie
import Definitions.hex_24.hex_4c.Def_Formalism_LocalToGlobal_KernelLattices_KerMemPin
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a1.hex_88.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTransport
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_e7.hex_7c.Def_Formalism_LocalToGlobal_BesselHermitianTheta_MinfDensity
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
import Definitions.hex_f7.hex_18.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TrueColumnTupleTrivialEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Cls
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : G.Inst D L} {Gl : G.LatInst D} {K : G.Consts} {Y : DivX D} {cX : ExtraC}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {ex : Extra D L hT Gi Gl K Y cX}

theorem GlobalTheory.Core.Cls.SelC.Joints.sig_piG_mem {s : SelC ex} (J : s.Joints) (k : Fin 2) :
    Forms.sigD D ((s.cols.forms D.u₀).gl.piG k : D.host.E) ∈ D.host.K := by sorry
