-- Prove2me | Theorems.hex_b4.hex_3a.Thm_Formalism_L2_Ker_phiT_smul
-- name    : Formalism.L2.Ker.phiT_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:37:48.90291+00:00
-- url     : https://prove2.me/theorems/b43acad5-9be4-5af7-990b-c34dc67ec7f7
-- title:
--   Ker: phi T smul
-- statement:
--   The Ker construction uses the phi T smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean#L69-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/KerEquivFr.lean#L69-L95

import Mathlib
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Ker.phiT_smul (K : Type) [Field K] {a b : ℕ} {ST SG SG' : Finset (HeightOneSpectrum (𝓞 E))}
    (d : DecoSet E a ST SG) (d' : DecoSet E b ST SG') (γ : UF E a) (h : GLG E a SG) (γ' : UF E b) (h' : GLG E b SG')
    (x : HomE E a b) :
    phiT K ((γ, h) • d).1 ((γ', h') • d').1 (γ'.1.toLinearMap ∘ₗ x ∘ₗ γ.1.symm.toLinearMap) = phiT K d.1 d'.1 x := by sorry
