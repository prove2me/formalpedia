-- Prove2me | Theorems.hex_da.hex_3e.Thm_TCS500_Atlas_TCS7460
-- name    : TCS500.Atlas.TCS7460
-- status  : Open
-- author  : @vasek rozhon
-- created : 2026-12-08T04:56:30.563622+00:00
-- url     : https://prove2.me/theorems/da3e3aad-748b-5a70-8bbf-8162db2d4383
-- title:
--   Blind signatures from one-way functions alone (TCS-7460)
-- statement:
--   Does the existence of arbitrary one-way functions imply a classical plain-model blind-signature scheme with concurrent blindness and one-more unforgeability, allowing polynomially many interaction rounds and non-black-box constructions?
--
--   The security parameter $\lambda$ is supplied in unary. Honest algorithms are uniform probabilistic polynomial-time machines. Security quantifies over nonuniform polynomial-size probabilistic circuits with polynomially many oracle queries. All message, instance and witness lengths in the experiment are polynomial in $\lambda$. Use the [negligible-function convention](https://vaclavrozhon.github.io/atlas/definitions.html#crypto). The model supplies no random oracle, trusted hardware or additional computational assumption.
--
--   Assume a uniform polynomial-time family $f_\lambda:\{0,1\}^\lambda\to\{0,1\}^{\ell(\lambda)}$ with polynomially bounded output length. For uniform $X\in\{0,1\}^\lambda$, every admissible adversary given $\lambda$ and $f_\lambda(X)$ has negligible probability of returning any $\lambda$-bit $x'$ with $f_\lambda(x')=f_\lambda(X)$. Collisions are allowed.
--
--   KeyGen generates a signer key pair (pk,sk). A polynomial-round interactive protocol between Signer(sk) and User(pk,m) gives the user a signature sigma or an abort symbol. Deterministic Verify(pk,m,sigma) checks signatures. Messages have polynomial length. Honest executions yield accepted signatures except with negligible probability. The scheme has no CRS or globally accessible oracle.
--
--   Blindness is tested against a malicious signer that chooses a public key and two equal-length messages m0,m1. A hidden uniform bit b assigns mb to one honest-user session and m(1-b) to another. The signer interleaves both sessions arbitrarily with any further polynomially many sessions on messages of its own choice. If both challenge users finish, it receives their final signatures ordered by message (m0 first, m1 second), without session labels; if either aborts it receives only the common failure notification instead of either signature. Together with its entire interaction view, this must give only negligible advantage in guessing b. Honest users verify signatures before reporting success; malformed public keys may lead to abort.
--
--   For one-more unforgeability a malicious user interacts with an honest signer under an honest public key in any polynomial number q of sessions, scheduled concurrently. It wins by outputting q+1 accepted message-signature pairs with pairwise distinct messages. Here q counts all sessions initiated, including aborted sessions; no stronger completed-session accounting is required. The win probability must be negligible for every polynomial-size adversary. Signer sessions use fresh random coins. This fixes the session-count convention explicitly. Signatures need not be unique, and no ideal-world universally composable security or extraction is demanded.
--
--   Give a complete Lean-checked construction and correctness, blindness and one-more-unforgeability reductions from arbitrary one-way functions, or refute the unrestricted implication. Black-box-only separations and constructions in a global random-oracle model do not settle the plain-model target.
-- source:
--   TCS-7460, Blind signatures from one-way functions alone, formal statement and definitions, https://vaclavrozhon.github.io/atlas/index.html#TCS-7460. Jonathan Katz; Dominique Schröder; Arkady Yerukhimovich Impossibility of Blind Signatures From One-Way Permutations, Abstract and introduction; black-box scope. https://www.dominique-schroeder.de/publications/2011_Impossibility_of_Blind_Signatures_from_One-Way_Permutations.pdf. Primary Lean formulation: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedBlind.lean (Atlas500.B.Extended.blindSignatures).

import Definitions.hex_db.hex_52.Def_TCS500_B_Interactive

theorem TCS500.Atlas.TCS7460 :
    Atlas500.B.Extended.blindSignatures := by sorry
