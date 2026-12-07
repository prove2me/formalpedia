-- Prove2me | Theorems.hex_49.hex_4e.Thm_GlobalTheory_Mem_Col2_TC_StepZero_dn_deco_of
-- name    : GlobalTheory.Mem.Col2.TC.StepZero.dn_deco_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:44:53.264822+00:00
-- url     : https://prove2.me/theorems/494e4cdc-015c-55ee-a212-a1ad563727c1
-- title:
--   Step Zero: dn deco of
-- statement:
--   The Step Zero construction uses the dn deco of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L89-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LvSameZero.lean#L89-L99

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_fb.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwJSym
import Definitions.hex_2b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsForgetsFrames
import Definitions.hex_32.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepZeroClassesBijectiveSameDeco
import Definitions.hex_07.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LvSameZero
import Theorems.hex_92.hex_63.Thm_Formalism_L2_Forms_FormsTied_dn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.StepZero
open GlobalTheory.LvT.StartTie
variable {X : Fields} {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 X.E))} {y : Ys X n}

theorem GlobalTheory.Mem.Col2.TC.StepZero.dn_deco_of (p : PtY ST SG Q y) (P : ST) (g : Sp X.E n → 𝓞 X.E ⧸ P.1.asIdeal)
    (hN : (p.1.1.deco.1.dn P g).Ok → (p.mv (p.1.1.deco.dn P g)).1.1.deco.1.N = (p.1.1.deco.1.dn P g).N) :
    (p.mv (p.1.1.deco.dn P g)).1.1.deco = p.1.1.deco.dn P g := by sorry
