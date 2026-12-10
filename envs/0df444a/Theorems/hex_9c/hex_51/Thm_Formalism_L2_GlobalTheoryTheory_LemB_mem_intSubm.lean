-- Prove2me | Theorems.hex_9c.hex_51.Thm_Formalism_L2_GlobalTheoryTheory_LemB_mem_intSubm
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.mem_intSubm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T01:07:39.657298+00:00
-- url     : https://prove2.me/theorems/9c51e292-b064-5c1a-ac7a-3e64a13324f4
-- title:
--   Lem B: mem int Subm
-- statement:
--   The Lem B construction uses the mem int Subm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/IntSpanLeRat.lean#L29-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/IntSpanLeRat.lean#L29-L41

import Definitions.hex_b5.hex_5f.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_SecondBranchCoordinatesOfSurjectivity
import Definitions.hex_68.hex_7b.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_LocalGlobalOfBasisIndependence
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_IntSpanLeRat
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LemB.mem_intSubm (w : D.what₂.places.Pl) {N : ℕ} (lam : D.what₂.Tau → DomWeight N)
    (p : MvPolynomial (D.what₂.Tau × Fin N × Fin N) ℂ) : p ∈ intSubm D w lam → p ∈ Formalism.L2.Forms.IntSpan D w lam := by sorry
