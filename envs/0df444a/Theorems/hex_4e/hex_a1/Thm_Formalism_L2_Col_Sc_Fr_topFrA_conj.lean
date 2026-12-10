-- Prove2me | Theorems.hex_4e.hex_a1.Thm_Formalism_L2_Col_Sc_Fr_topFrA_conj
-- name    : Formalism.L2.Col.Sc.Fr.topFrA_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:34:32.471129+00:00
-- url     : https://prove2.me/theorems/4ea15cae-28f1-558a-93a3-f460c05c9c78
-- title:
--   Fr: top Fr A conj
-- statement:
--   The Fr construction uses the top Fr A conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFrA.lean#L155-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwFrA.lean#L155-L167

import Definitions.hex_6d.hex_7e.Def_Formalism_LocalToGlobal_Columns_StabilizerMapTopIndexAlt
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_a0.hex_84.Def_Formalism_LocalToGlobal_Columns_XiTopTilRefHolds
import Definitions.hex_8b.hex_e8.Def_Formalism_LocalToGlobal_Columns_ChainTwFrA
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col Formalism.L2.Col.Sc Formalism.L2.Col.Sc.Fr
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} (u : Pr.Word)
  {SG' : Finset (HeightOneSpectrum (𝓞 X.E))} (hSG : Pr.vGs ⊆ SG') (ΛM : LevFam X.E X.K (R.N R.m - 1) SG')
open Classical

theorem Formalism.L2.Col.Sc.Fr.topFrA_conj (hQS : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∈ SG') (hPr : Pr.Ok) (hpi : ∀ w : SG', Pr.piT u ∉ w.1.asIdeal)
    (P : {P // P ∈ QE sel (mu : Chr X.F X.E X.K)}) (d : DecoSet X.E (R.N R.m - 1) ∅ SG') (s : (ptGSD W ΛM).G) (x : Sp X.E (R.N R.m))
    (l : Fin (R.N R.m)) :
    ((topFrA (R := R) sel mu u hSG hQS).fr P d)⁻¹ ((extR R hSG (s.1, s.2.1)).1.1 ((topFrA (R := R) sel mu u hSG hQS).fr P d x)) l =
      if h : l.1 < R.N R.m - 1 then
        ((d.1.liftFr ⟨P.1, hQS P.1 P.2⟩)⁻¹ (s.1.1 (d.1.liftFr ⟨P.1, hQS P.1 P.2⟩ (fun i : Fin (R.N R.m - 1) => x ⟨i.1, by omega⟩))))
          ⟨l.1, h⟩
      else x l := by sorry
