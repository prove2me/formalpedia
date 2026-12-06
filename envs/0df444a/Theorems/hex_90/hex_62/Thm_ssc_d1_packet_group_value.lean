-- Prove2me | Theorems.hex_90.hex_62.Thm_ssc_d1_packet_group_value
-- name    : ssc_d1_packet_group_value
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:39.957649+00:00
-- url     : https://prove2.me/theorems/9062440d-3185-5b32-956d-e0e248999891
-- title:
--   The group contribution is an ordered-port child network contraction
-- statement:
--   For fixed exponent choices, the group coefficient and source forms sum to the contraction of a bipartite child with retained vertices on one side and one packet tensor per packet on the other. Each packet entry depends only on its own ordered port bits.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D.4.6, child network with local packet routines. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_88.hex_f0.Def_SscPacketEntry

theorem ssc_d1_packet_group_value {R : Type} [CommSemiring R] {n old packets : ℕ}
    (left : Fin old → List (Fin n)) (right : Fin packets → List (Fin n))
    (entry : Fin old → List Bool → R) {σ τ : Fin packets → Type}
    [∀ v, Fintype (σ v)] [∀ v, DecidableEq (σ v)] [∀ v, Fintype (τ v)]
    (rows : ∀ v, List Bool → List (R × (σ v → R)))
    (forms : ∀ v, List Bool → τ v → R)
    (target : (Σ v, σ v) →₀ ℕ) (source : ∀ v, τ v → ℕ) :
    let retained := fun (x : Fin n → Bool) => Finset.univ.prod (fun v => entry v ((left v).map x))
    let polynomial := fun (x : Fin n → Bool) => MvPolynomial.C (retained x) *
      Finset.univ.prod (fun v => MvPolynomial.rename (Sigma.mk v)
        (((rows v ((right v).map x)).map Ssc.D1.affineRow).prod))
    Finset.univ.sum (fun x : Fin n → Bool => (polynomial x).coeff target *
      Finset.univ.prod (fun v => Finset.univ.prod (fun z => forms v ((right v).map x) z ^ source v z))) =
    Finset.univ.sum (fun x : Fin n → Bool => retained x * Finset.univ.prod (fun v =>
      Ssc.D1.packetTensor (rows v) (forms v) (target.split v) (source v) ((right v).map x))) := by sorry
