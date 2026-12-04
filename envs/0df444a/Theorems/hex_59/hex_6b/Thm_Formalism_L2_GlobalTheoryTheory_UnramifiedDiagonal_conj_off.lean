-- Prove2me | Theorems.hex_59.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_conj_off
-- name    : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.conj_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:26:52.631098+00:00
-- url     : https://prove2.me/theorems/596b3e04-82e5-5f03-b53a-b8206afc28e1
-- title:
--   Unramified Diagonal: conj off
-- statement:
--   The Unramified Diagonal construction uses the conj off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/DiaSame.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/UnramifiedDiagonal/DiaSame.lean#L14-L22

import Definitions.hex_4c.hex_53.Def_Formalism_SharpRestriction_GlobalSchurBounds_LemmaBSecondBranchOfLength
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_ea.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.conj_off (v : HeightOneSpectrum (𝓞 D.host.F))
    (η δ : UPts (sigD D) (gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F))
    (hη : ∀ v', v' ≠ v → bc (prV (E := D.host.E) v') η.1 = 1)
    (hδ : ∀ v', v' ≠ v → bc (prV (E := D.host.E) v') δ.1 = 1) :
    ∀ v', v' ≠ v → bc (prV (E := D.host.E) v') (δ⁻¹ * η * δ).1 = 1 := by sorry
