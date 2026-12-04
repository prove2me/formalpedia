-- Prove2me | Theorems.hex_70.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_LemB_V0_residue_nat_ne_zero_level_zero
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.V0.residue_nat_ne_zero_level_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:20:52.87476+00:00
-- url     : https://prove2.me/theorems/702d9fd0-dc1b-5392-a17e-903c539ba424
-- title:
--   V0: residue nat ne zero level zero
-- statement:
--   The V0 construction uses the residue nat ne zero level zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/ValuationDetBasisChangeZero.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/ValuationDetBasisChangeZero.lean#L13-L23

import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_88.hex_3b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_PowSmulLatticeLeWeightLatticeTop
import Definitions.hex_b2.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_ValuationDetBasisChangeZero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB Formalism.L2.GlobalTheoryTheory.LemB.V0
open Formalism.BasicNotions NumberField Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)

theorem Formalism.L2.GlobalTheoryTheory.LemB.V0.residue_nat_ne_zero_level_zero (Tt : Forms0 D u) (v : (D.mem u).A.vT) (s : ℕ) (hs : ¬ (D.mem u).A.T ∣ s) :
    Tt.atT.res v (s : 𝓞 D.host.E) ≠ 0 := by sorry
